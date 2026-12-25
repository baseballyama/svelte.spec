import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.type-parameters'],
	description: 'Type parameters followed by an invalid parameter list are rejected with expected_token in a component without lang="ts" that has TypeScript syntax later, since the snippet does not match with TypeScript either (expected failure: the reference accepts the list when it parses again with TypeScript, and reports js_parse_error)',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
