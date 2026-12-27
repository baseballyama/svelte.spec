/* eslint-disable no-undef */
export const steps = [
	() => $state,
	() => $derived,
	() => $effect,
	() => $inspect,
	() => $props,
	() => $bindable,
	() => $undeclared,
	() => { $bindable = undefined; },
	() => $bindable,
	() => { $state = 1; },
	() => $state,
	() => $derived,
	() => $effect,
	() => $inspect,
	() => $props,
	() => $bindable,
	() => { $derived = 2; },
	() => { $state = 3; },
	() => $state,
	() => $derived,
	() => $effect,
	() => { $effect = 4; },
	() => { $inspect = 5; },
	() => { $props = 6; },
	() => { $bindable = 7; },
	() => $state,
	() => $derived,
	() => $effect,
	() => $inspect,
	() => $props,
	() => $bindable,
	() => { $state = undefined; },
	() => $state,
	() => { $derived = undefined; },
	() => $derived,
	() => { $effect = undefined; },
	() => $effect,
	() => { $inspect = undefined; },
	() => $inspect,
	() => { $props = undefined; },
	() => $props,
	() => { $bindable = undefined; },
	() => $bindable,
	() => { $props = 8; },
	() => $props
];
/** The accessors are global: other tests of the process read them. */
export const reset = () => {
	$state = undefined;
	$derived = undefined;
	$effect = undefined;
	$inspect = undefined;
	$props = undefined;
	$bindable = undefined;
};
