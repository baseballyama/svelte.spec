import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.instance-reexport"],
	description: "export { x } from '...' in the instance script is accepted",
	kind: 'compile',
});
