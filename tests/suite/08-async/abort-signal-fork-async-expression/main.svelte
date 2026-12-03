<script>
	import { fork, getAbortSignal } from 'svelte';

	let n = $state(0);
	let f = null;
	const resolvers = [];

	function load(n) {
		console.log(`started ${n}`);

		getAbortSignal().onabort = () => {
			console.log(`aborted ${n}`);
		};

		if (n === 0) return n;
		return new Promise((resolve) => resolvers.push(() => resolve(n)));
	}
</script>

<button onclick={() => (f = fork(() => n++))}>fork</button>
<button onclick={() => f.commit()}>commit</button>
<button onclick={() => f.discard()}>discard</button>
<button onclick={() => resolvers.pop()?.()}>resolve</button>

<p>{await load(n)}</p>
