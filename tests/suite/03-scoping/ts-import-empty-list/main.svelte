<script module lang="ts">
	import {} from './dep.js';
</script>

<script lang="ts">
	const loaded: boolean = globalThis.__ts_import_empty_list === true;
</script>

<p>{loaded ? 'loaded' : 'not loaded'}</p>
