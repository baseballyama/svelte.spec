import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.elseif-spelling"],
	description: "{:elseif} is rejected with block_invalid_elseif",
	kind: 'compile-error',
	error: { code: 'block_invalid_elseif' }
});
