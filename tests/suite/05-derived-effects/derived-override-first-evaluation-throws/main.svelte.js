let x = $state(1);
let d = $derived.by(() => {
	if (x) throw 'error ' + x;
	return x;
});

export function run() {
	const log = [];
	try {
		d = 5;
	} catch (e) {
		log.push('assignment threw ' + e);
	}
	log.push(d);
	x = 0;
	log.push(d);
	return log;
}
