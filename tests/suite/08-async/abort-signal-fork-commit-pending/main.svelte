<script>
	import { fork, getAbortSignal } from 'svelte';

	let n = $state(0);
	const resolvers = {};

	function load(value) {
		getAbortSignal().onabort = () => console.log('aborted ' + value);
		console.log('load ' + value);
		return new Promise((resolve) => (resolvers[value] = () => resolve(value)));
	}

	export function set(value) {
		n = value;
	}
	export function start_fork(value) {
		return fork(() => (n = value));
	}
	export function settle(value) {
		resolvers[value]();
	}
</script>

<p>{n} {await load(n)}</p>
