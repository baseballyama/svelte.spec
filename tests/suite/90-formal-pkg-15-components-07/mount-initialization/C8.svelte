<svelte:options runes={true} />

<script>
	import { mount } from 'svelte';
	import C9 from './C9.svelte';

	mount(C9, { target: document.createElement('div') });
</script>
