import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.hash', 'api.hydratable.csp.nonce-empty', 'api.hydratable.csp.none', 'api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.props-default', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 5, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: 's', q: 0, x: 's' } }, [
			['body', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta name=\"0\">","body":"<p>s-s</p><p>s-s</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: '', q: true, x: undefined }, csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta name=\"true\">","body":"<p>-</p><p>true-</p>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}],
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}]
		]],
		[{ csp: {} }, [
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta>","body":"<p>3-</p><p>-3</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ idPrefix: 'a-b', csp: { nonce: '', hash: true } }, [
			['html', {"error":"server_context_required"}],
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['await', {"head":"<meta>","body":"<p>3-</p><p>-3</p>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]],
		[{ idPrefix: 'a--b', csp: { nonce: '', hash: true } }, [
			['await', {"error":"invalid_id_prefix"}],
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}],
			['body', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { p: '', x: '<&' } }, [
			['head', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}],
			['await', {"head":"<meta>","body":"<p>-&lt;&amp;</p><p>-</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]]
	])
});
