<script>
	import { getContext } from 'svelte';
	import { key } from './keys.js';
</script>

<p>{getContext(key)} {getContext({})} {getContext(1)} {getContext('1')} {getContext(NaN)}</p>
