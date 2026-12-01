import { defineTest } from '#harness';

export default defineTest({
spec: ["source.tla.instance-allowed"],
	description: "Top-level await is accepted with experimental.async in runes mode",
	kind: 'compile',
	compileOptions: {"experimental":{"async":true}},
	warnings: []
});
