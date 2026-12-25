let flag = $state(true);
let a = $state(1);
let b = $state(2);
let d = $derived(flag ? a : b);

export function run() {
	const log = [d];
	flag = false;
	d = 99;
	log.push(d);
	b = 5;
	log.push(d);
	return log;
}
