<script module>
	import './setup.js';
	console.log(root + ' ' + fragment + ' ' + Main);
</script>

<script>
	let n = $state(0);
	const all = () => text + node + button + root_1 + anchor + props + push + Main;
	console.log(all());
</script>

<p>{root} {root_1} {fragment} {fragment_1} {text} {text_1} {button} {p} {node} {node_1} {consequent} {alternate} {Main} {anchor} {props} {get} {set} {state} {effect} {push} {renderer} {item} {index} {collection} {key} {each} {component} {event}</p>
{#if n === 0}<p>{consequent}{p}{text}{fragment}</p>{:else}<p>{alternate}{p}{text_1}{fragment_1}</p>{/if}
{#each ['1'] as text}<button onclick={() => { n++; console.log(text + node + button + item + all()); }}>{text}{node}</button>{/each}
{text}
