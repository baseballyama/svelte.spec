<script>
	import Setter from './Setter.svelte';
	import Getter from './Getter.svelte';
	import { getContext } from 'svelte';
</script>

<Setter /><Getter />
<span>{getContext('k') ?? 'none'}</span>
