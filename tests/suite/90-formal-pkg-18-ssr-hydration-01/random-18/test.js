import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.hash', 'api.hydratable.csp.nonce', 'api.hydratable.csp.nonce-empty', 'api.hydratable.csp.none', 'api.render.csp-invalid', 'api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 18, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { x: null } }, [
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['await', {"head":"<meta>","body":"<b>3-2</b><b>-2</b><b>-2</b><b>-2</b><span title=\"3\">3</span><span title=\"3\"></span>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 3, x: null }, idPrefix: 'a--b' }, [
			['await', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}],
			['html', {"error":"invalid_id_prefix"}],
			['html', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { p: 's', q: null, x: 3 }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { p: null, q: undefined, x: undefined }, csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta>","body":"<b>3-2</b><b>-2</b><b>-2</b><b>-2</b><span title=\"3\">3</span><span title=\"3\"></span>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}],
			['body', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}]
		]],
		[{ props: { p: undefined }, csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ props: { x: null }, csp: { nonce: 'n0' } }, [
			['head', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta>","body":"<b>3-2</b><b>-2</b><b>-2</b><b>-2</b><span title=\"3\">3</span><span title=\"3\"></span>","html":{"error":"html_deprecated"},"script":{"nonce":"n0"},"hashes":[]}]
		]]
	])
});
