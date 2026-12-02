<script>
	import { handlers } from 'svelte/legacy';
</script>

<button onclick={handlers((e) => { console.log('a'); e.stopImmediatePropagation(); }, () => console.log('b'))}>x</button>
