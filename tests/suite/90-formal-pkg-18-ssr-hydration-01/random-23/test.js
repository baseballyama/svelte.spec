import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.none', 'api.render.html-deprecated', 'api.render.id-prefix-invalid', 'api.render.props', 'api.render.props-default', 'api.render.thenable'],
	description: "Reading and awaiting render results of a random component that calls hydratable gives what the model says (seed 23, async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ props: { p: '<&', q: null } }, [
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['head', {"error":"server_context_required"}]
		]],
		[{ props: { q: 3 }, idPrefix: 'a--b', csp: { hash: true } }, [
			['await', {"error":"invalid_id_prefix"}],
			['await', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { p: true, x: 3 }, idPrefix: 'a--b', csp: {} }, [
			['html', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}],
			['head', {"error":"invalid_id_prefix"}]
		]],
		[{ props: { p: 3 }, csp: { nonce: 'n0' } }, [
			['body', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}],
			['html', {"error":"server_context_required"}]
		]],
		[{}, [
			['await', {"head":"<meta name=\"3\">","body":"<p>-3</p><b>3/</b><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['await', {"head":"<meta name=\"3\">","body":"<p>-3</p><b>3/</b><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ props: { p: 0, x: 3 }, idPrefix: '' }, [
			['await', {"head":"<meta name=\"0\">","body":"<p>3-0</p><b>0/</b><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}],
			['await', {"head":"<meta name=\"0\">","body":"<p>3-0</p><b>0/</b><i>1</i>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]]
	])
});
