import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.nonce-empty'],
	description: "An empty nonce is as no nonce: no attribute, and a hash when hash is truthy",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ csp: { nonce: '' } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ csp: { nonce: '', hash: false } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":[]}]
		]],
		[{ csp: { nonce: '', hash: true } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{},"hashes":["hash of the script"]}]
		]]
	])
});
