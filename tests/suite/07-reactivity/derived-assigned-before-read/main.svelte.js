let a = $state(1);
let d = $derived.by(() => {
	console.log('evaluate ' + a);
	return a;
});

export const setA = (v) => (a = v);
export const setD = (v) => (d = v);
export const getD = () => d;
