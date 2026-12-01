<script>
	import { shared } from './define.svelte.js';
	let x = $state('a');
</script>

<ce-t-data-untracked foo={x}></ce-t-data-untracked>
<button onclick={() => shared.v++}>state</button>
<button onclick={() => (x = 'b')}>x</button>
