import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 17, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { x: 0 }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: true, x: 3 }, idPrefix: 'a' }, [
			['await', {"head":"<meta name=\"true\">","body":"<p>-3</p><b>-true</b><p>3-3</p><em>1</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', "<p>-3</p><b>-true</b><p>3-3</p><em>1</em>"],
			['body', "<p>-3</p><b>-true</b><p>3-3</p><em>1</em>"],
			['body', "<p>-3</p><b>-true</b><p>3-3</p><em>1</em>"]
		]],
		[{ csp: { hash: true } }, [
			['await', {"head":"<meta name=\"3\">","body":"<p>-3</p><b>-3</b><p>3-3</p><div><b>-3</b><span title=\"3\">3</span></div><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['head', "<meta name=\"3\">"],
			['head', "<meta name=\"3\">"],
			['html', "<p>-3</p><b>-3</b><p>3-3</p><div><b>-3</b><span title=\"3\">3</span></div><em>2</em>"]
		]],
		[{ props: { p: '', x: null }, csp: { hash: true } }, [
			['html', "<p>-3</p><p>-</p><div><b>-3</b><span title=\"\">3</span></div><em>2</em>"],
			['html', "<p>-3</p><p>-</p><div><b>-3</b><span title=\"\">3</span></div><em>2</em>"],
			['body', "<p>-3</p><p>-</p><div><b>-3</b><span title=\"\">3</span></div><em>2</em>"],
			['await', {"head":"<meta name=\"\">","body":"<p>-3</p><p>-</p><div><b>-3</b><span title=\"\">3</span></div><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: 0, q: '<&', x: '<&' } }, [
			['await', {"head":"<meta name=\"0\">","body":"<p>-&lt;&amp;</p><p>0-0</p><div><b>-&lt;&amp;</b><span title=\"0\">&lt;&amp;</span></div><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['html', "<p>-&lt;&amp;</p><p>0-0</p><div><b>-&lt;&amp;</b><span title=\"0\">&lt;&amp;</span></div><em>2</em>"],
			['body', "<p>-&lt;&amp;</p><p>0-0</p><div><b>-&lt;&amp;</b><span title=\"0\">&lt;&amp;</span></div><em>2</em>"],
			['html', "<p>-&lt;&amp;</p><p>0-0</p><div><b>-&lt;&amp;</b><span title=\"0\">&lt;&amp;</span></div><em>2</em>"]
		]],
		[{ props: { q: undefined } }, [
			['await', {"head":"<meta name=\"3\">","body":"<p>-3</p><b>-3</b><p>3-3</p><div><b>-3</b><span title=\"3\">3</span></div><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['html', "<p>-3</p><b>-3</b><p>3-3</p><div><b>-3</b><span title=\"3\">3</span></div><em>2</em>"],
			['html', "<p>-3</p><b>-3</b><p>3-3</p><div><b>-3</b><span title=\"3\">3</span></div><em>2</em>"],
			['html', "<p>-3</p><b>-3</b><p>3-3</p><div><b>-3</b><span title=\"3\">3</span></div><em>2</em>"]
		]]
	])
});
