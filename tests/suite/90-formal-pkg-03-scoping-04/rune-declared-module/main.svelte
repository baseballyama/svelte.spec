<script module>
	import { call } from './stores.js';
	import { named as state } from './exports.js';
	import derived from './exports.js';
	const effect = call('effect');
	let props = call('props');
	var bindable = call('bindable');
	function inspect() {}
	inspect.subscribe = call('inspect').subscribe;
	class host {
		static subscribe = call('host').subscribe;
	}
</script>

<script>
	const all = [$state('y'), $derived('y'), $effect('y'), $props('y'), $bindable('y'), $inspect('y'), $host('y')].join();
</script>

<p>{all}</p>
<p>{$state('x')}</p>
<p>{$derived('x')}</p>
<p>{$effect('x')}</p>
<p>{$props('x')}</p>
<p>{$bindable('x')}</p>
<p>{$inspect('x')}</p>
<p>{$host('x')}</p>
