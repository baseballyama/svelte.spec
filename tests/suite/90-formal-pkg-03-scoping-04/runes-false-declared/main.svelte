<svelte:options runes={false} />

<script>
	import './globals.js';
	import derived from './exports.js';
	import { call } from './stores.js';
	const state = call('state');
</script>

<p>{$state('x')}</p>
<p>{$derived('x')}</p>
<p>{$effect('x')}</p>
