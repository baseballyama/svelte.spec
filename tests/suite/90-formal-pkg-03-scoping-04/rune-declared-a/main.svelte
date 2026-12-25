<script>
	import { call } from './stores.js';
	const state = call('state');
	let derived = call('derived');
	var effect = call('effect');
	function props() {}
	props.subscribe = call('props').subscribe;
	class bindable {
		static subscribe = call('bindable').subscribe;
	}
	import { named as inspect } from './exports.js';
	import host from './exports.js';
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
