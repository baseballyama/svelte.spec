<script>
	import { fork } from 'svelte';

	const object = $state({});

	function run() {
		const f = fork(() => {
			object.x = 1;
			console.log('in fork: ' + ('x' in object) + ' ' + Object.keys(object).join());
		});
		console.log('outside: ' + ('x' in object) + ' ' + Object.keys(object).join());
		f.discard();
		console.log('discarded: ' + ('x' in object) + ' ' + Object.keys(object).join());
	}
</script>

<p>{'x' in object}</p>
<button onclick={run}>run</button>
