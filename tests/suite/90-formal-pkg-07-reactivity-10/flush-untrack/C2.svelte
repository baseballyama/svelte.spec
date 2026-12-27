<script>
	import { untrack } from 'svelte';
	import { V, api } from './api.js';

	api.call('untrack', () => untrack(() => api.raise('from the script')));
</script>

{api.none(api.say('not reached'))}
