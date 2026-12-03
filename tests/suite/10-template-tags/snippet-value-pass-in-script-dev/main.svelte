<script>
	import { fn } from './fn.js';
	let variable = $state('var');
	const kind = fn(test);
</script>

{#snippet test()}{variable}{/snippet}
<p>{kind} {@render test()}</p>
