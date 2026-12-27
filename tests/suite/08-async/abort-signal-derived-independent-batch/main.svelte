<script>
	import { getAbortSignal } from 'svelte';

	let a = $state(0);
	let b = $state(0);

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
	export function set_b(value) {
		b = value;
	}

	const d = $derived.by(() => {
		const value = a + b;
		getAbortSignal().addEventListener('abort', () => console.log(`abort d(${value})`));
		return value;
	});
</script>

<p>{a} {b} {await q('q', d)}</p>
