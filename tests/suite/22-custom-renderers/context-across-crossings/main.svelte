<script>
	import Scene from './Scene.svelte';
	import { setContext } from 'svelte';
	setContext('k', 'from main');
</script>
<Scene />
