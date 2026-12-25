import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.props-default', 'api.render.thenable', 'async.ssr.sync-invalid'],
	description: "Reading and awaiting render results of a random component with await expressions gives what the model says (seed 10, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { x: '<&' } }, [
			['await', {"head":"","body":"<b>-</b><p>&lt;&amp;-&lt;&amp;</p><p>-n</p><p>-1</p><p>&lt;&amp;-&lt;&amp;</p><p>-n</p><p>-2</p><p>&lt;&amp;-&lt;&amp;</p><p>-n</p><p>-3</p><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"","body":"<b>-</b><p>&lt;&amp;-&lt;&amp;</p><p>-n</p><p>-1</p><p>&lt;&amp;-&lt;&amp;</p><p>-n</p><p>-2</p><p>&lt;&amp;-&lt;&amp;</p><p>-n</p><p>-3</p><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ idPrefix: 'a', csp: { nonce: 'n0' } }, [
			['await', {"head":"","body":"<b>-</b><p>-</p><p>-n</p><p>-1</p><p>-</p><p>-n</p><p>-2</p><p>-</p><p>-n</p><p>-3</p><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"","body":"<b>-</b><p>-</p><p>-n</p><p>-1</p><p>-</p><p>-n</p><p>-2</p><p>-</p><p>-n</p><p>-3</p><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[{ props: { p: '<&', q: '', x: true }, idPrefix: 'a--b', csp: { nonce: 'n0' } }, [
			['await', {"error":"invalid_id_prefix"}],
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { q: '<&' } }, [
			['body', {"error":"await_invalid"}],
			['body', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}]
		]],
		[{ props: { p: '<&', x: undefined }, csp: { hash: true } }, [
			['await', {"head":"","body":"<b>&lt;&amp;-&lt;&amp;</b><p>-</p><b>1-</b><em>1</em><p>-1</p><p>-</p><b>2-</b><em>1</em><p>-2</p><p>-</p><b>3-</b><em>1</em><p>-3</p><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}],
			['await', {"head":"","body":"<b>&lt;&amp;-&lt;&amp;</b><p>-</p><b>1-</b><em>1</em><p>-1</p><p>-</p><b>2-</b><em>1</em><p>-2</p><p>-</p><b>3-</b><em>1</em><p>-3</p><em>1</em><i>1</i>","html":{"error":"html_deprecated"},"script":null,"hashes":[]}]
		]],
		[undefined, [
			['html', {"error":"await_invalid"}],
			['html', {"error":"await_invalid"}],
			['head', {"error":"await_invalid"}]
		]]
	])
});
