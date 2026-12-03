<script>
	import { writable, fromStore, toStore } from 'svelte/store';
	import { createSubscriber } from 'svelte/reactivity';

	const count = writable(1);
	const from = fromStore(count);
	const to = toStore(() => from.current * 10);
	let external = 0;
	/** @type {() => void} */
	let notify = () => {};
	const subscribe = createSubscriber((update) => {
		notify = update;
	});
	const ext = {
		get current() {
			subscribe();
			return external;
		}
	};
</script>

<p>{from.current} {$to} {ext.current}</p>
<button on:click={() => count.update((n) => n + 1)}>inc</button>
<button on:click={() => { external += 1; notify(); }}>ext</button>
