import { defineTest } from '#harness';
import { runSessions } from '../_lib/run.js';

export default defineTest({
	spec: ['api.render.csp-invalid'],
	description: "render throws invalid_csp exactly when nonce and hash are both truthy (async mode)",
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	testServer: (ctx) => runSessions(ctx, [
		[{ csp: { nonce: undefined, hash: undefined } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: undefined, hash: '' } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: undefined, hash: false } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: undefined, hash: 'v' } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: undefined, hash: true } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: undefined, hash: 0 } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: undefined, hash: 1 } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: undefined } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: '' } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: false } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: 'v' } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: true } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: 0 } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: '', hash: 1 } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: 'n', hash: undefined } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: 'n', hash: '' } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: 'n', hash: false } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: 'n', hash: 'v' } }, {"error":"invalid_csp"}],
		[{ csp: { nonce: 'n', hash: true } }, {"error":"invalid_csp"}],
		[{ csp: { nonce: 'n', hash: 0 } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: 'n', hash: 1 } }, {"error":"invalid_csp"}],
		[{ idPrefix: '--', csp: { hash: true, nonce: 'n' } }, {"error":"invalid_csp"}],
		[{ csp: { hash: true } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]],
		[{ csp: { nonce: 'n' } }, [
			['body', "<p>A1||A1!</p><p></p><u>1</u><u>2</u><b>fallback/A1!</b><em>A1</em>"]
		]]
	])
});
