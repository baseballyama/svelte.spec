<script>
	import { logged } from './store.js';
	let store = $state(undefined);
</script>

<button onclick={() => (store = logged('foo', 'foo'))}>foo</button>
<button onclick={() => (store = undefined)}>none</button>
<button onclick={() => (store = logged('bar', 'bar'))}>bar</button>
<p>{String($store)}</p>
