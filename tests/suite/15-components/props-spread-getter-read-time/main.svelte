<script>
	import Show from './Show.svelte';
	import { shared } from './shared.js';
	shared.n = 0;
	const obj = {
		get v() {
			return `n=${shared.n}`;
		}
	};
</script>

<Show {...obj} />
