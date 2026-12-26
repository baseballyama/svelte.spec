<script>
	import { render } from 'svelte/server';
	import Identifier from './Identifier.svelte';
	import IdentifierGiven from './IdentifierGiven.svelte';
	import Own from './Own.svelte';

	function run(component) {
		try {
			return render(component).body;
		} catch (e) {
			return e.name;
		}
	}
</script>

<p>Identifier: {@html run(Identifier)}</p>
<p>IdentifierGiven: {@html run(IdentifierGiven)}</p>
<p>Own: {@html run(Own)}</p>
