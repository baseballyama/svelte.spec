<script>
	let { object } = $props();
	const sites = [
		() => {
			{
				object.count += 1;
			}
		},
		() => {
			{
				// svelte-ignore ownership_invalid_mutation
				object.count += 1;
			}
		},
		() => {
			{
				// svelte-ignore hydration_html_changed
				object.count += 1;
			}
		},
		() => {
			{
				//svelte-ignore hydration_html_changed, ownership_invalid_mutation prose
				object.count += 1;
			}
		},
		() => {
			{
				// svelte-ignore hydration_html_changed ownership_invalid_mutation
				object.count += 1;
			}
		},
		() => {
			{
				// svelte-ignore: ownership_invalid_mutation
				object.count += 1;
			}
		},
		() => {
			{
				// other
				// svelte-ignore ownership_invalid_mutation
				object.count += 1;
			}
		},
		() => {
			// svelte-ignore ownership_invalid_mutation
			{
				object.count += 1;
			}
		},
		() => {
			// svelte-ignore ownership_invalid_mutation
			{
				// svelte-ignore hydration_html_changed
				object.count += 1;
			}
		},
		() => {
			// svelte-ignore hydration_html_changed
			{
				object.count += 1;
			}
		}
	];
	export function op(i) {
		sites[i]();
	}
</script>

<p>{object.count}</p>
