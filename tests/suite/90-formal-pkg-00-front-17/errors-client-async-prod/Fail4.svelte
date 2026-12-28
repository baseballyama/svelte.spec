<script>
	import { code } from './code.js';

	let { report } = $props();
	let n = $state(0);
	async function load() {
		report(code(() => (n = 1)));
	}
	const d = $derived(await load());
</script>

<p>{d}</p>
