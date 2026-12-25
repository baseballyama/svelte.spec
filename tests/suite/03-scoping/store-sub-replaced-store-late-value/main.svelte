<script>
	import { writable } from 'svelte/store';

	const a = writable(1);
	const b = writable(2);
	let s = a;

	// this subscriber is called before that of the store subscription
	a.subscribe((v) => {
		if (v === 7) {
			s = b;
			console.log($s);
		}
	});

	console.log($s);
	a.set(7);
	console.log($s);
</script>
