<script>
	import Child from './Child.svelte';

	let raw = $state.raw({ value: 2 });
	let v = $state(4);
	let accessors = {
		get value() {
			return v;
		},
		set value(x) {
			v = x;
		}
	};
	let p = $state(5);
	let proxy = new Proxy(
		{},
		{
			get(target, prop, receiver) {
				return prop === 'value' ? p : Reflect.get(target, prop, receiver);
			},
			set(target, prop, value, receiver) {
				if (prop === 'value') {
					p = value;
					return true;
				}
				return Reflect.set(target, prop, value, receiver);
			}
		}
	);
</script>

<input bind:value={raw.value} />
<Child bind:value={raw.value} />
<input bind:value={accessors.value} />
<input bind:value={proxy.value} />
<Child bind:value={accessors.value} />
<Child bind:value={proxy.value} />
