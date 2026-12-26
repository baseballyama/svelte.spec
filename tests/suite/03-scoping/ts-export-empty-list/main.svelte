<script module lang="ts">
	export {} from './dep.js';
</script>

<script lang="ts">
	const loaded: boolean = globalThis.__ts_export_empty_list === true;
</script>

<p>{loaded ? 'loaded' : 'not loaded'}</p>
