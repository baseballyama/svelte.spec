<script>
	import { once } from 'svelte/legacy';
	const log = (label) => () => console.log(label);
	const shared = once(log('shared'));
</script>

<button onclick={once(log('a'))}>a</button>
<button onclick={once(log('b'))}>b</button>
<button onclick={shared}>c</button>
<button onclick={shared}>d</button>
