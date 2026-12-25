let n = $state(1);
const log = [];
let assigned = $derived.by(() => {
	log.push(`assigned ${n}`);
	return n;
});
let unused = $derived.by(() => {
	log.push('unused');
	return n;
});

export function run() {
	n = 2;
	assigned = 10;
	log.push(assigned);
	return log;
}
