export const one = 1;
export const yes = true;
/** Reads the global variables from code that Svelte does not compile. */
export const globals = {
	$state: () => $state,
	$derived: () => $derived,
	$effect: () => $effect,
	$inspect: () => $inspect,
	$props: () => $props,
	$bindable: () => $bindable,
	$host: () => $host
};
