<script>
	import { onMount } from 'svelte';
	import { script, ran, att } from './run.js';
	script('else');
	onMount(() => ran('onMount', 'else mount'));
</script>

<u {@attach att('u attachment')}></u>
