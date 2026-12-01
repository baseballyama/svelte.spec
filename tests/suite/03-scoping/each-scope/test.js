import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.each","scope.shadowing"],
	description: "The collection and the else branch are evaluated outside the each scope; the key and the body inside it",
	kind: 'runtime',
	html: "<ul><li>x</li><li>y</li></ul><p>true</p>"
});
