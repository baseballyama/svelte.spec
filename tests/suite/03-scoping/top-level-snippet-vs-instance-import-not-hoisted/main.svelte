<script>
	import { s } from './s.js';
	let n = $state(1);
	const kind = typeof s;
	function later() {
		return typeof s;
	}
</script>

{#snippet s()}
	<p>snippet {n}</p>
{/snippet}

{@render s()}
<i>{kind}</i>
<b>{later()}</b>
<u>{typeof s}</u>
<button onclick={() => n++}>inc</button>
