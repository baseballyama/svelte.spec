<svelte:options runes />
<script>
	import { fail } from '../lib.js';
</script>

<div {@attach fail('attachment')}>{fail('content')}</div>
