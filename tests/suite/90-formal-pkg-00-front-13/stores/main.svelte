<script>
	import Old from './Old.svelte';
	import { state, derived } from './stores.js';

	const target = document.body;
	const a = $state(1);
	const b = [$state(2), $derived, $state];
	const c = f($derived);
	new Old({ target });
	new Old({ target, props: {} });
	new Old({ props: {} });
	const d = new Old({ target });
</script>

{a}{b}{c}{d}
