import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.hydratable.csp.nonce'],
	description: "The script element of hydratable values has the nonce of the csp option",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ csp: { nonce: 'abc123' } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{"nonce":"abc123"},"hashes":[]}]
		]],
		[{ csp: { nonce: 'r4nd+/==' } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{"nonce":"r4nd+/=="},"hashes":[]}]
		]],
		[{ csp: { nonce: 'abc', hash: false } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{"nonce":"abc"},"hashes":[]}]
		]],
		[{ csp: { nonce: 'x', hash: '' } }, [
			['await', {"head":"<meta name=\"m\">","body":"<p>&lt;/script>&lt;!--</p><p>second</p>","html":{"error":"html_deprecated"},"script":{"nonce":"x"},"hashes":[]}]
		]]
	])
});
