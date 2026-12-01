<script>
	import { createEventDispatcher, beforeUpdate, afterUpdate } from 'svelte';
	import * as legacy from 'svelte/legacy';

	const names = [
		'asClassComponent',
		'createClassComponent',
		'run',
		'handlers',
		'createBubbler',
		'preventDefault',
		'stopPropagation',
		'stopImmediatePropagation',
		'self',
		'trusted',
		'once',
		'passive',
		'nonpassive'
	];
	const missing = names.filter((name) => typeof legacy[name] !== 'function');
	if (typeof createEventDispatcher !== 'function') missing.push('createEventDispatcher');
	if (typeof beforeUpdate !== 'function') missing.push('beforeUpdate');
	if (typeof afterUpdate !== 'function') missing.push('afterUpdate');
</script>

<p>{missing.length === 0 ? 'ok' : missing.join(',')}</p>
