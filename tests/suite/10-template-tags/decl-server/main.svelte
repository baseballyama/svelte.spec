{let count = $state(5)}
{const double = $derived(count * 2)}
{const plain = count + 1}
<p>{count} {double} {plain}</p>
