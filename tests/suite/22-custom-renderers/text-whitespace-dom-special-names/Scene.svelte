<svelte:options customRenderer="./renderer.js" />
<script>let v = $state('v');</script>
<div>
	<svg> <a></a> <b></b> </svg>
	<div> <a></a> <b></b> </div>
	<table> <tr> <td>x</td> <td>y</td> </tr> </table>
	<select> <option>a</option> <option>b</option> </select>
	<svg> <text> <tspan>a</tspan> <tspan>{v}</tspan> </text> </svg>
	<svg> <x> <a></a> <b></b> </x> </svg>
</div>
