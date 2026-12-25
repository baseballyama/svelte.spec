import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-alias', 'api.render.html-deprecated', 'api.render.props', 'api.render.props-default', 'api.render.result', 'api.render.sync-mode-await', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component without asynchronous work gives what the model says (seed 14, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: 3, q: '<&', x: true } }, [
			['await', {"head":"<meta name=\"3\">","body":"<p>&lt;&amp;-true</p><b>true-3</b><p>true-x</p><p>true-y</p><em>1</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['html', "<p>&lt;&amp;-true</p><b>true-3</b><p>true-x</p><p>true-y</p><em>1</em>"],
			['html', "<p>&lt;&amp;-true</p><b>true-3</b><p>true-x</p><p>true-y</p><em>1</em>"],
			['html', "<p>&lt;&amp;-true</p><b>true-3</b><p>true-x</p><p>true-y</p><em>1</em>"]
		]],
		[{ props: { q: undefined, x: undefined }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ idPrefix: 'a' }, [
			['await', {"head":"<meta>","body":"<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"]
		]],
		[undefined, [
			['await', {"head":"<meta>","body":"<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"]
		]],
		[{ idPrefix: 'a-b', csp: {} }, [
			['await', {"head":"<meta>","body":"<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['body', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['html', "<p>-false</p><b>false-</b><p>false-x</p><p>false-y</p><em>2</em>"]
		]],
		[{ props: { q: 0, x: undefined } }, [
			['await', {"head":"<meta>","body":"<p>0-false</p><b>false-0</b><p>false-x</p><p>false-y</p><em>2</em>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['head', "<meta>"],
			['html', "<p>0-false</p><b>false-0</b><p>false-x</p><p>false-y</p><em>2</em>"],
			['body', "<p>0-false</p><b>false-0</b><p>false-x</p><p>false-y</p><em>2</em>"]
		]]
	])
});
