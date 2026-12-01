let n = $state(1);
let d = $derived(n * 2);

export function run() {
	console.log(d);
	n = 5;
	console.log(d);
}
