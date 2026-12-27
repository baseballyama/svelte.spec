<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);

	const requests = new Map();

	function q(key, value) {
		console.log(`${key}(${value})`);
		return new Promise((fulfil) => requests.set(`${key}(${value})`, fulfil));
	}

	export function settle(key, value) {
		requests.get(key)(value);
	}

	export function set_a(value) {
		a = value;
	}

	const d = $derived.by(() => {
		const value = a;
		getAbortSignal().addEventListener('abort', () => console.log(`abort ${value}`));
		return value;
	});

	$effect(() => {
		console.log(`effect ${d}`);
	});
</script>

<p>{a} {await q('q', a)}</p>
