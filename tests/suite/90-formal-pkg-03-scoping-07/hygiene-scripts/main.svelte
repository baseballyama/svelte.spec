<script module>
	let template = 'm-template';
	let first_child = 'm-first_child';
	let sibling = 'm-sibling';
	let append = 'm-append';
	let fragment_2 = 'm-fragment_2';
	let span = 'm-span';
	const all = () => template + first_child + sibling + append + fragment_2 + span;
</script>

<script>
	let root = 'i-root';
	let root_1 = $state('i-root_1');
	let fragment = 'i-fragment';
	let fragment_1 = $state('i-fragment_1');
	let text = 'i-text';
	let text_1 = $state('i-text_1');
	let button = 'i-button';
	let p = $state('i-p');
	let node = 'i-node';
	let node_1 = $state('i-node_1');
	let consequent = 'i-consequent';
	let alternate = $state('i-alternate');
	let Main = 'i-Main';
	let anchor = $state('i-anchor');
	let props = 'i-props';
	let get = $state('i-get');
	let set = 'i-set';
	let state = $state('i-state');
	let effect = 'i-effect';
	let push = $state('i-push');
	let renderer = 'i-renderer';
	let item = $state('i-item');
	let index = 'i-index';
	let collection = $state('i-collection');
	let key = 'i-key';
	let each = $state('i-each');
	let component = 'i-component';
	let event = $state('i-event');
</script>

<p>{root} {root_1} {fragment} {fragment_1} {text} {text_1} {button} {p} {node} {node_1} {consequent} {alternate} {Main} {anchor} {props} {get} {set} {state} {effect} {push} {renderer} {item} {index} {collection} {key} {each} {component} {event}</p>
<p>{all()} {template} {first_child} {sibling} {append} {fragment_2} {span}</p>
{#if root}<span>{consequent}{root_1}</span>{:else}{alternate}{/if}
{#each ['1'] as x}<button onclick={() => (root_1 += x)}>{root_1}{text}{node}</button>{/each}
<button onclick={() => { const text_1 = 'local'; const button = (p) => p + text_1 + root; console.log(button('argument ') + get); }}>{button}</button>
