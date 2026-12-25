import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid', 'api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 28, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: 's', q: 3, x: '<&' } }, [
			['body', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}]
		]],
		[{ props: { p: 0, q: '', x: true }, idPrefix: 'a--b' }, [
			['head', {"error":"invalid_id_prefix"}],
			['html', {"error":"invalid_id_prefix"}],
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { p: 3, x: 3 }, csp: { nonce: 'n0' } }, [
			['await', {"head":"<meta><meta name=\"3\">","body":"<b>-3</b><b>3/</b><div><p>-</p><span title=\"3\"></span><em>1</em></div><p>-3</p><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"3\">","body":"<b>-3</b><b>3/</b><div><p>-</p><span title=\"3\"></span><em>1</em></div><p>-3</p><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ idPrefix: 'a' }, [
			['body', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}]
		]],
		[{ props: { p: true, x: '<&' }, csp: { hash: true } }, [
			['await', {"head":"<meta><meta name=\"&lt;&amp;\">","body":"<b>-&lt;&amp;</b><b>&lt;&amp;/</b><div><p>-</p><span title=\"true\"></span><em>1</em></div><p>-&lt;&amp;</p><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"<meta><meta name=\"&lt;&amp;\">","body":"<b>-&lt;&amp;</b><b>&lt;&amp;/</b><div><p>-</p><span title=\"true\"></span><em>1</em></div><p>-&lt;&amp;</p><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}]
	])
});
