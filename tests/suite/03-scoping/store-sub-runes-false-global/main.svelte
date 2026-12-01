<script context="module">
	import { writable } from 'svelte/store';
	globalThis.scopingLowerStore = writable('lower');
</script>

<p>{$scopingLowerStore}</p>
