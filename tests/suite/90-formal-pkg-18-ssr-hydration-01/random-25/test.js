import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.nonce', 'api.hydratable.csp.none', 'api.render.csp-invalid', 'api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 25, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { x: 3 }, idPrefix: 'a-b', csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { x: undefined }, idPrefix: 'a' }, [
			['await', {"head":"<meta name=\"2\">","body":"<b>-2</b><b>2/</b><p>-</p><p>-</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]],
		[{ props: { p: 3, q: '', x: 's' }, idPrefix: '', csp: { nonce: 'n0' } }, [
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"2\">","body":"<b>3-2</b><b>2/3</b><p>3-</p><p>3-</p>","html":{"error":"html_deprecated"},"script":{"nonce":"n0"},"hashes":[]}]
		]],
		[{ props: { q: '<&' } }, [
			['await', {"head":"<meta name=\"2\">","body":"<b>-2</b><b>2/</b><p>-&lt;&amp;</p><p>-&lt;&amp;</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}]
		]],
		[{ props: { q: 3 }, idPrefix: 'a--b' }, [
			['body', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}],
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { q: '', x: 3 } }, [
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"2\">","body":"<b>-2</b><b>2/</b><p>-</p><p>-</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]]
	])
});
