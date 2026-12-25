<script module>
	const read = () => typeof s;
</script>

<script>
	import { b as s } from './dep.js';
	let n = $state(1);
	const set = () => (n = 2);
	const r = () => typeof s;
</script>

{#snippet s()}<button onclick={set}>{n}</button>{/snippet}

<i>{read()}</i><i>{r()}</i>{@render s()}{#if true}<i>{((v) => typeof v)(s)}</i>{/if}
