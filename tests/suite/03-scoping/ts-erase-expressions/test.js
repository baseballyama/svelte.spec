import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.expressions","ts.lang"],
	description: "as, satisfies, non-null, angle-bracket assertions and instantiation expressions evaluate to their operand",
	kind: 'runtime',
	html: "<p>x,2,1,3,y,function,4</p><p>11</p>"
});
