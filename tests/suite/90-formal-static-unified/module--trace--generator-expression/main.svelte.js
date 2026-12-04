export const g = function* () {
	$inspect.trace();
	yield 1;
};
